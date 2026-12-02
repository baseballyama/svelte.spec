import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.stop-managed', 'event.delegate.native-stop', 'event.delegate.managed-boundary', 'event.delegate.redispatch'],
	description: 'Managed listeners and stopping propagation: stopPropagation in a managed listener does not skip the other listeners of the same node but stopImmediatePropagation does; a delegated descendant that stops propagation (immediately or not) skips the managed listeners of its ancestor; a native listener that stops propagation skips the delegated handlers; capture listeners follow the DOM rules; nothing reaches listeners added to the mount target after mount; the same event object dispatched twice gives the same result (ported from runtime-runes/event-on-stop-propagation)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs, flushSync, window }) {
		const { on } = await import('svelte/events');
		const [propagation, immediate, descendant, descendant_immediate, native, capture, root, reset] =
			target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [section] = target.querySelectorAll('section');

		const cleanups = [
			on(target, 'click', () => logs.push('root first')),
			on(target, 'click', () => logs.push('root second'))
		];

		const cases = [
			[propagation, 'delegated, first, second'],
			[immediate, 'delegated, first'],
			[descendant, 'descendant'],
			[descendant_immediate, 'descendant immediate'],
			[native, 'child, native, parent'],
			[capture, 'capture first, capture second'],
			[root, 'root descendant']
		];

		try {
			for (const [button, expected] of cases) {
				for (let i = 0; i < 2; i++) {
					button.click();
					flushSync();
					assert.htmlEqual(output.innerHTML, expected);
					assert.deepEqual(logs, []);

					reset.click();
					flushSync();
					assert.htmlEqual(output.innerHTML, '');
					assert.deepEqual(logs, []);
				}
			}

			const event = new window.MouseEvent('click', { bubbles: true });
			for (let i = 0; i < 2; i++) {
				section.dispatchEvent(event);
				flushSync();
				assert.htmlEqual(output.innerHTML, 'first, second');
				assert.deepEqual(logs, []);

				reset.click();
				flushSync();
			}
		} finally {
			for (const cleanup of cleanups) cleanup();
		}
	}
});

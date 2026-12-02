import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.delegated', 'event.attach.direct'],
	description: 'Event attributes of elements inside children snippets rendered by a component, inside svelte:boundary and inside a key block (also after the key block re-creates its content) are attached',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync, window }) {
		for (const cls of ['snippet', 'boundary', 'key']) {
			const b = target.querySelector('.' + cls);
			b.click();
			b.dispatchEvent(new window.Event('ping'));
		}
		target.querySelector('.rekey').click();
		flushSync();
		const key = target.querySelector('.key');
		key.click();
		key.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, [
			'snippet click',
			'snippet ping',
			'boundary click',
			'boundary ping',
			['key click', 0],
			['key ping', 0],
			['key click', 1],
			['key ping', 1]
		]);
	}
});

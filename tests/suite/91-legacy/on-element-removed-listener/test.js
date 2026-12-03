import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element'],
	description: 'An element re-created by a block gets the listener of its on: directive again (adapted from runtime-legacy/event-handler-removal; that sample also checks that removing a focused element does not call its on:blur handler, which is not ported: whether the host fires blur on removal is host-dependent, and whether the removed element keeps its listener is implementation-defined)',
	kind: 'runtime',
	html: '<button class="toggle">toggle</button><input><p>0</p>',
	test({ target, assert, flushSync, window }) {
		const old = target.querySelector('input');
		old.dispatchEvent(new window.Event('blur'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, '1');
		target.querySelector('.toggle').click();
		flushSync();
		assert.equal(target.querySelector('input'), null);
		target.querySelector('.toggle').click();
		flushSync();
		const input = target.querySelector('input');
		assert.notEqual(input, old);
		input.dispatchEvent(new window.Event('blur'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, '2');
	}
});

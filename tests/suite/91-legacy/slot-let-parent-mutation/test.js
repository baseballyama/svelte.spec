import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props-reactive', 'legacy.props.object-change'],
	description: 'When the parent mutates an object that the child passes back as a slot prop, the slot content is updated (ported from runtime-legacy/component-slot-let-mutated)',
	kind: 'runtime',
	html: '<button>mutate</button><div><span>hello</span></div>',
	async test({ target, assert, tick }) {
		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>mutate</button><div><span>bye</span></div>');
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.adopt'],
	description: 'A call of mount in an instance script while the component is hydrated does not disturb the hydration: the elements of the server output are adopted',
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, assert }) {
		assert.equal(target.querySelector('b').getAttribute('data-server'), 'yes');
		assert.htmlEqual(target.innerHTML, '<b data-server="yes">after</b>');
	}
});

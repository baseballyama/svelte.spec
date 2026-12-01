import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.exports-bind', 'legacy.props.exports-bind.destroy'],
	description: 'A binding to an export of a legacy child receives the export value, and is set to null when the child is destroyed (client only: the server does not destroy instances)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>hide</button><p>42</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><p>null</p>');
	}
});

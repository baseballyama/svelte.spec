import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.before-update', 'legacy.lifecycle.self-write', 'legacy.lifecycle.server'],
	description: 'beforeUpdate of children in an each block runs before their template is created, for existing items when their prop changes and for added items at their initialization; the state it writes is shown; the server never calls it (ported from runtime-legacy/before-render-chain)',
	kind: 'runtime',
	html: '<span>3</span><span>2</span><span>1</span><button>x</button>',
	ssrHtml: '<span>XX</span><span>XX</span><span>XX</span><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<span>1</span><span>2</span><span>3</span><span>4</span><span>5</span><button>x</button>');
	}
});

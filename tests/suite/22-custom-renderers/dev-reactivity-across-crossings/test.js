import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.reactivity"],
	description: "In development mode, props passed across crossings stay reactive in both directions, and no runtime warning is emitted",
	kind: 'runtime',
	compileOptions: { dev: true, experimental: { customRenderer: true } },
		html: '<button>1</button> <custom-root></custom-root>',
		ssrHtml: '<button>1</button>',
		test({ assert, target, flushSync }) {
			assert.equal(serialize(target), '<button>1</button> <custom-root><box>1<dom-host><p>1 10</p></dom-host></box></custom-root>');
			target.querySelector('button').click();
			flushSync();
			fire(find(target, 'box'), 'click');
			flushSync();
			assert.equal(serialize(target), '<button>2</button> <custom-root><box>2<dom-host><p>2 11</p></dom-host></box></custom-root>');
		}
});

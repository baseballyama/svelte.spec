import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.fallback'],
	description: 'After a local assignment, a prop with a non-simple fallback reads the fallback again when the parent getter re-runs and still yields undefined',
	kind: 'runtime',
	html: '<button>1</button><button>rerun</button>',

	test({ target, assert, flushSync }) {
		const [child, rerun] = target.querySelectorAll('button');
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>5</button><button>rerun</button>');
		rerun.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>rerun</button>');
	}
});

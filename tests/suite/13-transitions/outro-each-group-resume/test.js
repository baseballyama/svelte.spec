import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.each-group-resume'],
	description: 'When the only item of an outro group that is still outroing is selected again, the other items of the group are removed during that update',
	kind: 'runtime',
	html: '<button>remove</button><button>restore 3</button><p>1</p><p>2</p><p>3</p>',

	test({ target, assert, flushSync, raf }) {
		const [remove, restore] = target.querySelectorAll('button');
		remove.click();
		flushSync();
		raf.tick(50);
		assert.htmlEqual(target.innerHTML, '<button>remove</button><button>restore 3</button><p>1</p><p>2</p><p>3</p>');
		restore.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>remove</button><button>restore 3</button><p>1</p><p>3</p>');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>remove</button><button>restore 3</button><p>1</p><p>3</p>');
	}
});

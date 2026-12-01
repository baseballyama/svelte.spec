import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.each-group', 'transition.outro.wait'],
	description: 'Items removed from an each block by one update stay until the outros of all of them have finished, including an item whose outro has no duration and an item without transitions, and are then removed together',
	kind: 'runtime',
	html: '<button>remove</button><p>1</p><p>2</p><p>3</p><p>4</p><p>5</p>',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>remove</button><p>1</p><p>2</p><p>3</p><p>4</p><p>5</p>');
		raf.tick(150);
		// the outro of 1 (100ms) has finished, the one of 2 (0ms) finished at once, 3 has none; 4 (200ms) is still running
		assert.htmlEqual(target.innerHTML, '<button>remove</button><p>1</p><p>2</p><p>3</p><p>4</p><p>5</p>');
		raf.tick(250);
		assert.htmlEqual(target.innerHTML, '<button>remove</button><p>5</p>');
	}
});

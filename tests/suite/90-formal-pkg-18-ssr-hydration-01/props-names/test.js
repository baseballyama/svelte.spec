import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.props', 'api.render.props-default'],
	description: "The root instance receives the props option by the names of its properties, and a fallback value can use the props before it (without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { a: 'A', x: 'X', c: 2, z: 3 } }, [
			['body', "<p>A|A?|2|3|</p><i>1</i>"]
		]],
		[{ props: { a: 'A', x: 'X', c: 2, z: 3 } }, [
			['await', {"head":"","body":"<p>A|A?|2|3|</p><i>1</i>","html":"<p>A|A?|2|3|</p><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { x: 'X', b: 'B', y: 'Y' } }, [
			['body', "<p>1|B|||</p><i>1</i>"]
		]],
		[{ props: { x: 'X', b: 'B', y: 'Y' } }, [
			['await', {"head":"","body":"<p>1|B|||</p><i>1</i>","html":"<p>1|B|||</p><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { a: null, b: undefined } }, [
			['body', "<p>|null?|||</p><i>1</i>"]
		]],
		[{ props: { a: null, b: undefined } }, [
			['await', {"head":"","body":"<p>|null?|||</p><i>1</i>","html":"<p>|null?|||</p><i>1</i>","script":null,"hashes":[]}]
		]],
		[undefined, [
			['body', "<p>1|1?|||</p><i>1</i>"]
		]],
		[undefined, [
			['await', {"head":"","body":"<p>1|1?|||</p><i>1</i>","html":"<p>1|1?|||</p><i>1</i>","script":null,"hashes":[]}]
		]]
	])
});

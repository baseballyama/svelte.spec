import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.props-default'],
	description: "Without the props option every prop of the root takes its fallback value, as with an empty object (without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[undefined, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[undefined, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{}, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{}, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: {} }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ props: {} }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: undefined }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ props: undefined }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: 'p' }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ idPrefix: 'p' }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ csp: {} }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ csp: {} }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]]
	])
});

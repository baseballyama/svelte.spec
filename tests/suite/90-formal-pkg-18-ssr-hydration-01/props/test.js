import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.props'],
	description: "The root instance receives the props option: declared props, fallback values and the rest object (without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { a: '<x>&', b: 'B"', c: [3], x: 1, id: 'i' } }, [
			['body', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>"],
			['head', "<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">"]
		]],
		[{ props: { a: '<x>&', b: 'B"', c: [3], x: 1, id: 'i' } }, [
			['await', {"head":"<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">","body":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>","html":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { b: 'only b' } }, [
			['body', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ props: { b: 'only b' } }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { a: undefined, b: 0, x: '' } }, [
			['body', "<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ props: { a: undefined, b: 0, x: '' } }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { a: null, c: [] } }, [
			['body', "<p>||null!</p><p></p><b>fallback/null!</b><em>null</em><i>1</i>"],
			['head', "<meta><meta name=\"fallback\">"]
		]],
		[{ props: { a: null, c: [] } }, [
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<p>||null!</p><p></p><b>fallback/null!</b><em>null</em><i>1</i>","html":"<p>||null!</p><p></p><b>fallback/null!</b><em>null</em><i>1</i>","script":null,"hashes":[]}]
		]]
	])
});

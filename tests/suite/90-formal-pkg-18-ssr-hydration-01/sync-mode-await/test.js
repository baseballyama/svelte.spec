import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.sync-mode-await', 'api.render.thenable'],
	description: "Awaiting the render result of a component without asynchronous work gives the head and body that reading them gives (without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { a: '<x>&', b: 'B"', c: [3], x: 1, id: 'i' } }, [
			['head', "<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">"],
			['body', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em>"],
			['await', {"head":"<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">","body":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em>","html":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em>","script":null,"hashes":[]}]
		]],
		[{ props: { a: '<x>&', b: 'B"', c: [3], x: 1, id: 'i' } }, [
			['await', {"head":"<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">","body":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em>","html":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em>","script":null,"hashes":[]}],
			['body', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em>"],
			['head', "<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">"]
		]],
		[{ props: { b: 'only b' } }, [
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['body', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ props: { b: 'only b' } }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}],
			['body', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ props: { a: undefined, b: 0, x: '' } }, [
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['body', "<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ props: { a: undefined, b: 0, x: '' } }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}],
			['body', "<p>A1|0|A1!</p><p title=\"0\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ props: { a: null, c: [] } }, [
			['head', "<meta><meta name=\"fallback\">"],
			['body', "<p>||null!</p><p></p><b>fallback/null!</b><em>null</em>"],
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<p>||null!</p><p></p><b>fallback/null!</b><em>null</em>","html":"<p>||null!</p><p></p><b>fallback/null!</b><em>null</em>","script":null,"hashes":[]}]
		]],
		[{ props: { a: null, c: [] } }, [
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<p>||null!</p><p></p><b>fallback/null!</b><em>null</em>","html":"<p>||null!</p><p></p><b>fallback/null!</b><em>null</em>","script":null,"hashes":[]}],
			['body', "<p>||null!</p><p></p><b>fallback/null!</b><em>null</em>"],
			['head', "<meta><meta name=\"fallback\">"]
		]],
		[undefined, [
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[undefined, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{}, [
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{}, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ props: {} }, [
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ props: {} }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ props: undefined }, [
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ props: undefined }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ idPrefix: 'p' }, [
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: 'p' }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ csp: {} }, [
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ csp: {} }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}],
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]]
	])
});

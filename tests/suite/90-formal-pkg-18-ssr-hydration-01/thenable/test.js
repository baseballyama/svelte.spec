import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.thenable', 'api.render.html-alias'],
	description: "Awaiting a render result gives an object with head, body and a list of hashes, whose html property is its body; awaiting it again gives the same (without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { a: '<x>&', b: 'B"', c: [3], x: 1, id: 'i' } }, [
			['await', {"head":"<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">","body":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>","html":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { a: '<x>&', b: 'B"', c: [3], x: 1, id: 'i' } }, [
			['then', {"head":"<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">","body":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>","html":"<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[undefined, [
			['then', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}],
			['then', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: '--' }, [
			['then', {"error":"invalid_id_prefix"}]
		]],
		[undefined, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ csp: { nonce: 'n' } }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ csp: { hash: true } }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>","script":null,"hashes":[]}]
		]]
	])
});

import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.result', 'api.render.html-alias'],
	description: "head, body and html of a render result give the strings of one render, in every order and any number of times (async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { a: '<x>&', b: 'B"', c: [3], x: 1, id: 'i' } }, [
			['head', "<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">"],
			['body', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>"],
			['html', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>"],
			['head', "<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">"],
			['body', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>"],
			['html', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>"]
		]],
		[{ props: { b: 'only b' } }, [
			['html', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['body', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['html', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"]
		]],
		[{ props: { a: '<x>&', b: 'B"', c: [3], x: 1, id: 'i' } }, [
			['body', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>"],
			['head', "<meta content=\"&lt;x>&amp;\"><meta name=\"&lt;x>&amp;\">"],
			['body', "<p>&lt;x>&amp;|B\"|&lt;x>&amp;!</p><p title=\"B&quot;\" id=\"i\">1</p><u>3</u><b>&lt;x>&amp;/B\"</b><em><x>&</em><i>1</i>"]
		]],
		[{ props: { b: 'only b' } }, [
			['html', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"],
			['html', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"],
			['body', "<p>A1|only b|A1!</p><p title=\"only b\"></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em><i>1</i>"]
		]]
	])
});

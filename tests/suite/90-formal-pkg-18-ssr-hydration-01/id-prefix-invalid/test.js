import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.id-prefix-invalid'],
	description: "Rendering fails with invalid_id_prefix exactly when idPrefix contains two consecutive hyphens (without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ idPrefix: '--' }, [
			['body', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: '--' }, [
			['html', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: '--' }, [
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a--' }, [
			['body', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a--' }, [
			['html', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a--' }, [
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: '--a' }, [
			['body', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: '--a' }, [
			['html', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: '--a' }, [
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a---b' }, [
			['body', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a---b' }, [
			['html', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a---b' }, [
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a-b--c' }, [
			['body', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a-b--c' }, [
			['html', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'a-b--c' }, [
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'é--' }, [
			['body', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'é--' }, [
			['html', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: 'é--' }, [
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ idPrefix: '' }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ idPrefix: '' }, [
			['html', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ idPrefix: '' }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: '-' }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ idPrefix: '-' }, [
			['html', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ idPrefix: '-' }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: 'a-' }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ idPrefix: 'a-' }, [
			['html', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ idPrefix: 'a-' }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: '-a-b-' }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ idPrefix: '-a-b-' }, [
			['html', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ idPrefix: '-a-b-' }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: '- -' }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ idPrefix: '- -' }, [
			['html', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ idPrefix: '- -' }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: undefined }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ idPrefix: undefined }, [
			['html', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"],
			['head', "<meta content=\"A1\"><meta name=\"fallback\">"]
		]],
		[{ idPrefix: undefined }, [
			['await', {"head":"<meta content=\"A1\"><meta name=\"fallback\">","body":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","html":"<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>","script":null,"hashes":[]}]
		]]
	])
});

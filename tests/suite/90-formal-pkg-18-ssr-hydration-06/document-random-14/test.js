import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 14) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"set": "long"
		},
		{
			"set": "q"
		},
		{
			"set": ""
		},
		{
			"set": "q"
		},
		{
			"click": "e1"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre>"
		},
		{
			"s": "long",
			"hits": [],
			"html": "<pre></pre>"
		},
		{
			"s": "q",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\">q</span><button id=\"e1\" title=\"q\">w</button>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre>"
		},
		{
			"s": "q",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\">q</span><button id=\"e1\" title=\"q\">w</button>"
		},
		{
			"s": "qe1",
			"hits": [
				"e1"
			],
			"html": "<pre></pre>"
		}
	])
});

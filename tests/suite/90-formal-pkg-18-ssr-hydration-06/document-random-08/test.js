import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 8) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e0"
		},
		{
			"click": "e1"
		},
		{
			"set": ""
		},
		{
			"click": "e5"
		},
		{
			"click": "e2"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"a\">w</span></div></div>"
		},
		{
			"s": "ae0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"ae0\">w</span></div></div>"
		},
		{
			"s": "ae0e1e0",
			"hits": [
				"e1",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"ae0e1e0\">w</span></div></div>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><div id=\"e3\"><span id=\"e4\" title=\"\"></span><button id=\"e5\" title=\"\"></button><button id=\"e6\" title=\"\"></button></div>"
		},
		{
			"s": "e5e3",
			"hits": [
				"e5",
				"e3"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"e5e3\">w</span></div></div>"
		},
		{
			"s": "e5e3e1e0",
			"hits": [
				"e1",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"e5e3e1e0\">w</span></div></div>"
		}
	])
});

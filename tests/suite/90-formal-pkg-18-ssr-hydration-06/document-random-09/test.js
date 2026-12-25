import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 9) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e3"
		},
		{
			"click": "e8"
		},
		{
			"set": "q"
		},
		{
			"click": "e4"
		},
		{
			"click": "e0"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"a\"><div id=\"e1\"><div id=\"e2\"><span id=\"e3\" title=\"a\">a a</span><button id=\"e4\">a</button><span id=\"e5\" title=\"a\">w</span></div><span id=\"e8\" title=\"a\">b a</span></div></div>"
		},
		{
			"s": "ae3e2",
			"hits": [
				"e3",
				"e2"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ae3e2\"><div id=\"e1\"><div id=\"e2\"><span id=\"e3\" title=\"ae3e2\">a ae3e2</span><button id=\"e4\">ae3e2</button><span id=\"e5\" title=\"ae3e2\">w</span></div><span id=\"e8\" title=\"ae3e2\">b ae3e2</span></div></div>"
		},
		{
			"s": "ae3e2e8",
			"hits": [
				"e8"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ae3e2e8\"><div id=\"e1\"><div id=\"e2\"><span id=\"e3\" title=\"ae3e2e8\">a ae3e2e8</span><button id=\"e4\">ae3e2e8</button><span id=\"e5\" title=\"ae3e2e8\">w</span></div><span id=\"e8\" title=\"ae3e2e8\">b ae3e2e8</span></div></div>"
		},
		{
			"s": "q",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"q\"><div id=\"e1\"><div id=\"e2\"><span id=\"e3\" title=\"q\">a q</span><button id=\"e4\">q</button><span id=\"e5\" title=\"q\">w</span></div><button id=\"e6\" title=\"q\">q</button><button id=\"e7\">u </button></div></div>"
		},
		{
			"s": "qe4e2",
			"hits": [
				"e4",
				"e2"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"qe4e2\"><div id=\"e1\"><div id=\"e2\"><span id=\"e3\" title=\"qe4e2\">a qe4e2</span><button id=\"e4\">qe4e2</button><span id=\"e5\" title=\"qe4e2\">w</span></div><span id=\"e8\" title=\"qe4e2\">b qe4e2</span></div></div>"
		},
		{
			"s": "qe4e2",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"qe4e2\"><div id=\"e1\"><div id=\"e2\"><span id=\"e3\" title=\"qe4e2\">a qe4e2</span><button id=\"e4\">qe4e2</button><span id=\"e5\" title=\"qe4e2\">w</span></div><span id=\"e8\" title=\"qe4e2\">b qe4e2</span></div></div>"
		}
	])
});

import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 12) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e0"
		},
		{
			"click": "e7"
		},
		{
			"set": "q"
		},
		{
			"click": "e4"
		},
		{
			"click": "e1"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\" title=\"a\"><div id=\"e2\"><span id=\"e3\" title=\"a\">a a</span></div><button id=\"e4\">b a</button><span id=\"e5\" title=\"a\">b a</span></div><span id=\"e6\">a a</span><button id=\"e7\" title=\"a\">b a</button></div>"
		},
		{
			"s": "ae0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\" title=\"ae0\"><div id=\"e2\"><span id=\"e3\" title=\"ae0\">a ae0</span></div><button id=\"e4\">b ae0</button><span id=\"e5\" title=\"ae0\">b ae0</span></div><span id=\"e6\">a ae0</span><button id=\"e7\" title=\"ae0\">b ae0</button></div>"
		},
		{
			"s": "ae0e7e0",
			"hits": [
				"e7",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\" title=\"ae0e7e0\"><div id=\"e2\"><span id=\"e3\" title=\"ae0e7e0\">a ae0e7e0</span></div><button id=\"e4\">b ae0e7e0</button><span id=\"e5\" title=\"ae0e7e0\">b ae0e7e0</span></div><span id=\"e6\">a ae0e7e0</span><button id=\"e7\" title=\"ae0e7e0\">b ae0e7e0</button></div>"
		},
		{
			"s": "q",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\" title=\"q\"><div id=\"e2\"><span id=\"e3\" title=\"q\">a q</span></div><button id=\"e4\">b q</button><span id=\"e5\" title=\"q\">b q</span></div><span id=\"e6\">a q</span><button id=\"e7\" title=\"q\">b q</button></div>"
		},
		{
			"s": "qe4e0",
			"hits": [
				"e4",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\" title=\"qe4e0\"><div id=\"e2\"><span id=\"e3\" title=\"qe4e0\">a qe4e0</span></div><button id=\"e4\">b qe4e0</button><span id=\"e5\" title=\"qe4e0\">b qe4e0</span></div><span id=\"e6\">a qe4e0</span><button id=\"e7\" title=\"qe4e0\">b qe4e0</button></div>"
		},
		{
			"s": "qe4e0e0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\" title=\"qe4e0e0\"><div id=\"e2\"><span id=\"e3\" title=\"qe4e0e0\">a qe4e0e0</span></div><button id=\"e4\">b qe4e0e0</button><span id=\"e5\" title=\"qe4e0e0\">b qe4e0e0</span></div><span id=\"e6\">a qe4e0e0</span><button id=\"e7\" title=\"qe4e0e0\">b qe4e0e0</button></div>"
		}
	])
});

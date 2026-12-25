import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 2) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e1"
		},
		{
			"click": "e3"
		},
		{
			"set": "z"
		},
		{
			"click": "e3"
		},
		{
			"click": "e4"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"a\"><div id=\"e1\" title=\"a\"><button id=\"e2\" title=\"a\">a</button><button id=\"e3\" title=\"a\">w</button></div><div id=\"e4\"><button id=\"e5\">a</button><button id=\"e6\">b a</button><span id=\"e7\" title=\"a\">a a</span></div></div>"
		},
		{
			"s": "ae1",
			"hits": [
				"e1"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ae1\"><div id=\"e1\" title=\"ae1\"><button id=\"e2\" title=\"ae1\">ae1</button><button id=\"e3\" title=\"ae1\">w</button></div><div id=\"e4\"><button id=\"e5\">ae1</button><button id=\"e6\">b ae1</button><span id=\"e7\" title=\"ae1\">a ae1</span></div></div>"
		},
		{
			"s": "ae1e3e1",
			"hits": [
				"e3",
				"e1"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ae1e3e1\"><div id=\"e1\" title=\"ae1e3e1\"><button id=\"e2\" title=\"ae1e3e1\">ae1e3e1</button><button id=\"e3\" title=\"ae1e3e1\">w</button></div><div id=\"e4\"><button id=\"e5\">ae1e3e1</button><button id=\"e6\">b ae1e3e1</button><span id=\"e7\" title=\"ae1e3e1\">a ae1e3e1</span></div></div>"
		},
		{
			"s": "z",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"z\"><div id=\"e1\" title=\"z\"><button id=\"e2\" title=\"z\">z</button><button id=\"e3\" title=\"z\">w</button></div><div id=\"e4\"><button id=\"e5\">z</button><button id=\"e6\">b z</button><span id=\"e7\" title=\"z\">a z</span></div></div>"
		},
		{
			"s": "ze3e1",
			"hits": [
				"e3",
				"e1"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ze3e1\"><div id=\"e1\" title=\"ze3e1\"><button id=\"e2\" title=\"ze3e1\">ze3e1</button><button id=\"e3\" title=\"ze3e1\">w</button></div><div id=\"e4\"><button id=\"e5\">ze3e1</button><button id=\"e6\">b ze3e1</button><span id=\"e7\" title=\"ze3e1\">a ze3e1</span></div></div>"
		},
		{
			"s": "ze3e1e4",
			"hits": [
				"e4"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ze3e1e4\"><div id=\"e1\" title=\"ze3e1e4\"><button id=\"e2\" title=\"ze3e1e4\">ze3e1e4</button><button id=\"e3\" title=\"ze3e1e4\">w</button></div><div id=\"e4\"><button id=\"e5\">ze3e1e4</button><button id=\"e6\">b ze3e1e4</button><span id=\"e7\" title=\"ze3e1e4\">a ze3e1e4</span></div></div>"
		}
	])
});

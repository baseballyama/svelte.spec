import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 3) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e1x"
		},
		{
			"click": "e4"
		},
		{
			"set": "q"
		},
		{
			"click": "e0"
		},
		{
			"click": "e5"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"a\">a a</span><button id=\"e1x\" title=\"x\">b a</button><button id=\"e1y\" title=\"y\">b a</button>"
		},
		{
			"s": "ae1x",
			"hits": [
				"e1x"
			],
			"html": "<pre></pre><span id=\"e0\" title=\"ae1x\">a ae1x</span><button id=\"e1x\" title=\"x\">b ae1x</button><button id=\"e1y\" title=\"y\">b ae1x</button><span id=\"e2\" title=\"ae1x\">u </span><div id=\"e3\" title=\"ae1x\"><button id=\"e4\">a ae1x</button><button id=\"e5\" title=\"ae1x\">b ae1x</button></div>"
		},
		{
			"s": "ae1xe4",
			"hits": [
				"e4"
			],
			"html": "<pre></pre><span id=\"e0\" title=\"ae1xe4\">a ae1xe4</span><button id=\"e1x\" title=\"x\">b ae1xe4</button><button id=\"e1y\" title=\"y\">b ae1xe4</button><span id=\"e2\" title=\"ae1xe4\">u </span><div id=\"e3\" title=\"ae1xe4\"><button id=\"e4\">a ae1xe4</button><button id=\"e5\" title=\"ae1xe4\">b ae1xe4</button></div>"
		},
		{
			"s": "q",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"q\">a q</span>"
		},
		{
			"s": "qe0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\" title=\"qe0\">a qe0</span><button id=\"e1x\" title=\"x\">b qe0</button><button id=\"e1y\" title=\"y\">b qe0</button><span id=\"e2\" title=\"qe0\">u </span><div id=\"e3\" title=\"qe0\"><button id=\"e4\">a qe0</button><button id=\"e5\" title=\"qe0\">b qe0</button></div>"
		},
		{
			"s": "qe0e5",
			"hits": [
				"e5"
			],
			"html": "<pre></pre><span id=\"e0\" title=\"qe0e5\">a qe0e5</span><button id=\"e1x\" title=\"x\">b qe0e5</button><button id=\"e1y\" title=\"y\">b qe0e5</button><span id=\"e2\" title=\"qe0e5\">u </span><div id=\"e3\" title=\"qe0e5\"><button id=\"e4\">a qe0e5</button><button id=\"e5\" title=\"qe0e5\">b qe0e5</button></div>"
		}
	])
});

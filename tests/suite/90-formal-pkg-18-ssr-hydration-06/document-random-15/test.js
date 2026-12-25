import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 15) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e3"
		},
		{
			"click": "e0x"
		},
		{
			"set": ""
		},
		{
			"click": "e4"
		},
		{
			"click": "e5"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><button id=\"e0x\">x</button><button id=\"e0y\">y</button><div id=\"e1\"><span id=\"e2\">b a</span><button id=\"e3\">b a</button></div>"
		},
		{
			"s": "ae3",
			"hits": [
				"e3"
			],
			"html": "<pre></pre><button id=\"e0x\">x</button><button id=\"e0y\">y</button><div id=\"e1\"><span id=\"e2\">b ae3</span><button id=\"e3\">b ae3</button></div>"
		},
		{
			"s": "ae3e0x",
			"hits": [
				"e0x"
			],
			"html": "<pre></pre><button id=\"e0x\">x</button><button id=\"e0y\">y</button><div id=\"e1\"><span id=\"e2\">b ae3e0x</span><button id=\"e3\">b ae3e0x</button></div>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><button id=\"e0x\">x</button><button id=\"e0y\">y</button><div id=\"e1\"><span id=\"e4\" title=\"\">t</span><span id=\"e5\" title=\"\">u </span></div>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><button id=\"e0x\">x</button><button id=\"e0y\">y</button><div id=\"e1\"><span id=\"e4\" title=\"\">t</span><span id=\"e5\" title=\"\">u </span></div>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><button id=\"e0x\">x</button><button id=\"e0y\">y</button><div id=\"e1\"><span id=\"e4\" title=\"\">t</span><span id=\"e5\" title=\"\">u </span></div>"
		}
	])
});

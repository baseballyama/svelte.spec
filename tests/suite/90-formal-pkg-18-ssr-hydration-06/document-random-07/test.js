import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 7) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e1"
		},
		{
			"click": "e2"
		},
		{
			"set": ""
		},
		{
			"click": "e4z"
		},
		{
			"click": "e3y"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"a\">b a</span></div><div id=\"e3z\"><span id=\"e4z\" title=\"a\">w</span><button id=\"e5z\">z</button><span id=\"e6z\">z</span></div><div id=\"e3x\"><span id=\"e4x\" title=\"a\">w</span><button id=\"e5x\">x</button><span id=\"e6x\">x</span></div></div>"
		},
		{
			"s": "ae0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"ae0\">b ae0</span></div><div id=\"e3x\"><span id=\"e4x\" title=\"ae0\">w</span><button id=\"e5x\">x</button><span id=\"e6x\">x</span></div><div id=\"e3y\"><span id=\"e4y\" title=\"ae0\">w</span><button id=\"e5y\">y</button><span id=\"e6y\">y</span></div><div id=\"e3z\"><span id=\"e4z\" title=\"ae0\">w</span><button id=\"e5z\">z</button><span id=\"e6z\">z</span></div></div>"
		},
		{
			"s": "ae0e2e0",
			"hits": [
				"e2",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"ae0e2e0\">b ae0e2e0</span></div><div id=\"e3x\"><span id=\"e4x\" title=\"ae0e2e0\">w</span><button id=\"e5x\">x</button><span id=\"e6x\">x</span></div><div id=\"e3y\"><span id=\"e4y\" title=\"ae0e2e0\">w</span><button id=\"e5y\">y</button><span id=\"e6y\">y</span></div><div id=\"e3z\"><span id=\"e4z\" title=\"ae0e2e0\">w</span><button id=\"e5z\">z</button><span id=\"e6z\">z</span></div></div>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"\">b </span></div><div id=\"e3z\"><span id=\"e4z\" title=\"\">w</span><button id=\"e5z\">z</button><span id=\"e6z\">z</span></div><div id=\"e3x\"><span id=\"e4x\" title=\"\">w</span><button id=\"e5x\">x</button><span id=\"e6x\">x</span></div></div>"
		},
		{
			"s": "e3ze0",
			"hits": [
				"e3z",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"e3ze0\">b e3ze0</span></div><div id=\"e3x\"><span id=\"e4x\" title=\"e3ze0\">w</span><button id=\"e5x\">x</button><span id=\"e6x\">x</span></div><div id=\"e3y\"><span id=\"e4y\" title=\"e3ze0\">w</span><button id=\"e5y\">y</button><span id=\"e6y\">y</span></div><div id=\"e3z\"><span id=\"e4z\" title=\"e3ze0\">w</span><button id=\"e5z\">z</button><span id=\"e6z\">z</span></div></div>"
		},
		{
			"s": "e3ze0e3ye0",
			"hits": [
				"e3y",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\"><div id=\"e1\"><span id=\"e2\" title=\"e3ze0e3ye0\">b e3ze0e3ye0</span></div><div id=\"e3x\"><span id=\"e4x\" title=\"e3ze0e3ye0\">w</span><button id=\"e5x\">x</button><span id=\"e6x\">x</span></div><div id=\"e3y\"><span id=\"e4y\" title=\"e3ze0e3ye0\">w</span><button id=\"e5y\">y</button><span id=\"e6y\">y</span></div><div id=\"e3z\"><span id=\"e4z\" title=\"e3ze0e3ye0\">w</span><button id=\"e5z\">z</button><span id=\"e6z\">z</span></div></div>"
		}
	])
});

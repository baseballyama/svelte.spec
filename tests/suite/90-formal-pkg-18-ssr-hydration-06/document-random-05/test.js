import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 5) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e3x"
		},
		{
			"click": "e2x"
		},
		{
			"set": ""
		},
		{
			"click": "e3x"
		},
		{
			"click": "e3z"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"a\"><span id=\"e1\" title=\"a\">a</span><button id=\"e2z\">u </button><button id=\"e3z\" title=\"z\">b z</button><button id=\"e2x\">u </button><button id=\"e3x\" title=\"x\">b x</button></div>"
		},
		{
			"s": "ae3xe0",
			"hits": [
				"e3x",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ae3xe0\"><span id=\"e1\" title=\"ae3xe0\">ae3xe0</span><button id=\"e2x\">u </button><button id=\"e3x\" title=\"x\">b x</button><button id=\"e2y\">u </button><button id=\"e3y\" title=\"y\">b y</button><button id=\"e2z\">u </button><button id=\"e3z\" title=\"z\">b z</button></div>"
		},
		{
			"s": "ae3xe0e2xe0",
			"hits": [
				"e2x",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ae3xe0e2xe0\"><span id=\"e1\" title=\"ae3xe0e2xe0\">ae3xe0e2xe0</span><button id=\"e2x\">u </button><button id=\"e3x\" title=\"x\">b x</button><button id=\"e2y\">u </button><button id=\"e3y\" title=\"y\">b y</button><button id=\"e2z\">u </button><button id=\"e3z\" title=\"z\">b z</button></div>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"\"><span id=\"e1\" title=\"\"></span><button id=\"e2z\">u </button><button id=\"e3z\" title=\"z\">b z</button><button id=\"e2x\">u </button><button id=\"e3x\" title=\"x\">b x</button></div>"
		},
		{
			"s": "e3xe0",
			"hits": [
				"e3x",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"e3xe0\"><span id=\"e1\" title=\"e3xe0\">e3xe0</span><button id=\"e2x\">u </button><button id=\"e3x\" title=\"x\">b x</button><button id=\"e2y\">u </button><button id=\"e3y\" title=\"y\">b y</button><button id=\"e2z\">u </button><button id=\"e3z\" title=\"z\">b z</button></div>"
		},
		{
			"s": "e3xe0e3ze0",
			"hits": [
				"e3z",
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"e3xe0e3ze0\"><span id=\"e1\" title=\"e3xe0e3ze0\">e3xe0e3ze0</span><button id=\"e2x\">u </button><button id=\"e3x\" title=\"x\">b x</button><button id=\"e2y\">u </button><button id=\"e3y\" title=\"y\">b y</button><button id=\"e2z\">u </button><button id=\"e3z\" title=\"z\">b z</button></div>"
		}
	])
});

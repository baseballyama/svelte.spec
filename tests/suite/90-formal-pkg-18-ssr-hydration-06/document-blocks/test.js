import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A button in an if block, a keyed each block and a key block mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "kx"
		},
		{
			"click": "kz"
		},
		{
			"set": "q"
		},
		{
			"click": "kx"
		},
		{
			"click": "d"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><div id=\"d\"><button id=\"b\">s a</button></div><button id=\"kz\">z</button><button id=\"kx\">x</button><span id=\"y\">a</span>"
		},
		{
			"s": "akx",
			"hits": [
				"kx"
			],
			"html": "<pre></pre><div id=\"d\"><button id=\"b\">s akx</button></div><span id=\"i\">long</span><button id=\"kx\">x</button><button id=\"ky\">y</button><button id=\"kz\">z</button><span id=\"y\">akx</span>"
		},
		{
			"s": "akxkz",
			"hits": [
				"kz"
			],
			"html": "<pre></pre><div id=\"d\"><button id=\"b\">s akxkz</button></div><span id=\"i\">long</span><button id=\"kx\">x</button><button id=\"ky\">y</button><button id=\"kz\">z</button><span id=\"y\">akxkz</span>"
		},
		{
			"s": "q",
			"hits": [],
			"html": "<pre></pre><div id=\"d\"><button id=\"b\">s q</button></div><button id=\"kz\">z</button><button id=\"kx\">x</button><span id=\"y\">q</span>"
		},
		{
			"s": "qkx",
			"hits": [
				"kx"
			],
			"html": "<pre></pre><div id=\"d\"><button id=\"b\">s qkx</button></div><span id=\"i\">long</span><button id=\"kx\">x</button><button id=\"ky\">y</button><button id=\"kz\">z</button><span id=\"y\">qkx</span>"
		},
		{
			"s": "qkxd",
			"hits": [
				"d"
			],
			"html": "<pre></pre><div id=\"d\"><button id=\"b\">s qkxd</button></div><span id=\"i\">long</span><button id=\"kx\">x</button><button id=\"ky\">y</button><button id=\"kz\">z</button><span id=\"y\">qkxd</span>"
		}
	])
});

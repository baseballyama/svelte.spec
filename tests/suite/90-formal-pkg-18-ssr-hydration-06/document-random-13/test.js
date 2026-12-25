import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 13) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e0"
		},
		{
			"click": "e2"
		},
		{
			"set": "z"
		},
		{
			"click": "e4"
		},
		{
			"click": "e2"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"a\"><span id=\"e1\" title=\"a\">a</span><div id=\"e2\" title=\"a\"><span id=\"e3\">a</span></div></div><button id=\"e4\">a</button>"
		},
		{
			"s": "ae0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ae0\"><span id=\"e1\" title=\"ae0\">ae0</span><div id=\"e2\" title=\"ae0\"><span id=\"e3\">ae0</span></div></div><button id=\"e4\">ae0</button>"
		},
		{
			"s": "ae0e0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ae0e0\"><span id=\"e1\" title=\"ae0e0\">ae0e0</span><div id=\"e2\" title=\"ae0e0\"><span id=\"e3\">ae0e0</span></div></div><button id=\"e4\">ae0e0</button>"
		},
		{
			"s": "z",
			"hits": [],
			"html": "<pre></pre><div id=\"e0\" title=\"z\"><span id=\"e1\" title=\"z\">z</span><div id=\"e2\" title=\"z\"><span id=\"e3\">z</span></div></div><button id=\"e4\">z</button>"
		},
		{
			"s": "ze4",
			"hits": [
				"e4"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ze4\"><span id=\"e1\" title=\"ze4\">ze4</span><div id=\"e2\" title=\"ze4\"><span id=\"e3\">ze4</span></div></div><button id=\"e4\">ze4</button>"
		},
		{
			"s": "ze4e0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><div id=\"e0\" title=\"ze4e0\"><span id=\"e1\" title=\"ze4e0\">ze4e0</span><div id=\"e2\" title=\"ze4e0\"><span id=\"e3\">ze4e0</span></div></div><button id=\"e4\">ze4e0</button>"
		}
	])
});

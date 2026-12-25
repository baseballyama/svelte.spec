import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 11) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"click": "e0"
		},
		{
			"click": "e0"
		},
		{
			"set": ""
		},
		{
			"click": "e0"
		},
		{
			"click": "e0"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\">a a</span>"
		},
		{
			"s": "ae0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\">a ae0</span>"
		},
		{
			"s": "ae0e0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\">a ae0e0</span>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\">a </span>"
		},
		{
			"s": "e0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\">a e0</span>"
		},
		{
			"s": "e0e0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\">a e0e0</span>"
		}
	])
});

import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 10) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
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
			"set": "z"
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
			"html": "<pre></pre><span id=\"e0\" title=\"a\">a</span>"
		},
		{
			"s": "ae0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\" title=\"ae0\">ae0</span>"
		},
		{
			"s": "ae0e0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\" title=\"ae0e0\">ae0e0</span>"
		},
		{
			"s": "z",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"z\">z</span>"
		},
		{
			"s": "ze0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\" title=\"ze0\">ze0</span>"
		},
		{
			"s": "ze0e0",
			"hits": [
				"e0"
			],
			"html": "<pre></pre><span id=\"e0\" title=\"ze0e0\">ze0e0</span>"
		}
	])
});

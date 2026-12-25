import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 4) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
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
			"html": "<pre></pre><span id=\"e0\" title=\"a\">w</span>"
		},
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"a\">w</span>"
		},
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"a\">w</span>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"\">w</span>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"\">w</span>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"\">w</span>"
		}
	])
});

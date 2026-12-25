import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 6) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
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
			"set": "long"
		},
		{
			"click": "e1"
		},
		{
			"click": "e1"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"a\">b a</span><span id=\"e1\">a a</span>"
		},
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"a\">b a</span><span id=\"e1\">a a</span>"
		},
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"a\">b a</span><span id=\"e1\">a a</span>"
		},
		{
			"s": "long",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"long\">b long</span><span id=\"e1\">a long</span>"
		},
		{
			"s": "long",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"long\">b long</span><span id=\"e1\">a long</span>"
		},
		{
			"s": "long",
			"hits": [],
			"html": "<pre></pre><span id=\"e0\" title=\"long\">b long</span><span id=\"e1\">a long</span>"
		}
	])
});

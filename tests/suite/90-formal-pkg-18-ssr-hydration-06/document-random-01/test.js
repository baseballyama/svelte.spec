import { defineTest } from '#harness';
import { runDocument } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: "A random template (seed 1) mounted into a target of another document: its nodes are in that document, and handlers and updates have the results of the global document (client only)",
	kind: 'runtime',
	modes: ['client'],
	test: (ctx) =>
		runDocument(ctx, [
		{
			"set": "q"
		},
		{
			"click": "e1x"
		},
		{
			"set": ""
		},
		{
			"set": "z"
		},
		{
			"set": "long"
		}
	], [
		{
			"s": "a",
			"hits": [],
			"html": "<pre></pre>"
		},
		{
			"s": "q",
			"hits": [],
			"html": "<pre></pre><span id=\"e0z\">a q</span><span id=\"e1z\">a q</span><div id=\"e2z\"><span id=\"e3z\">q</span><span id=\"e4z\">q</span></div><span id=\"e0x\">a q</span><span id=\"e1x\">a q</span><div id=\"e2x\"><span id=\"e3x\">q</span><span id=\"e4x\">q</span></div>"
		},
		{
			"s": "q",
			"hits": [],
			"html": "<pre></pre><span id=\"e0z\">a q</span><span id=\"e1z\">a q</span><div id=\"e2z\"><span id=\"e3z\">q</span><span id=\"e4z\">q</span></div><span id=\"e0x\">a q</span><span id=\"e1x\">a q</span><div id=\"e2x\"><span id=\"e3x\">q</span><span id=\"e4x\">q</span></div>"
		},
		{
			"s": "",
			"hits": [],
			"html": "<pre></pre>"
		},
		{
			"s": "z",
			"hits": [],
			"html": "<pre></pre>"
		},
		{
			"s": "long",
			"hits": [],
			"html": "<pre></pre>"
		}
	])
});

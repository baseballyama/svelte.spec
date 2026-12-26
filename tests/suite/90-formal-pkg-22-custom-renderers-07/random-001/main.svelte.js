import Root from './Root.svelte';
import { set } from './state.svelte.js';
import { run } from './record.js';

const options = { renderer: null, anchor: false, answers: [{"node":null,"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":null,"box":["fragment"],"old":[],"destroy":true},{"node":null,"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":null,"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":null,"box":["fragment"],"old":[],"destroy":true},{"node":null,"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":null,"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":null,"box":["fragment"],"old":[["text","old"]],"destroy":true}], set };
export const test = (assert, flushSync, steps) => run(assert, flushSync, Root, options, steps);

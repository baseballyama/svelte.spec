import Root from './Root.svelte';
import renderer from './z.js';
import { set } from './state.svelte.js';
import { run } from './record.js';

const options = { renderer: renderer, anchor: false, answers: [{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":null,"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":null,"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":null,"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":null,"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true}], set };
export const test = (assert, flushSync, steps) => run(assert, flushSync, Root, options, steps);

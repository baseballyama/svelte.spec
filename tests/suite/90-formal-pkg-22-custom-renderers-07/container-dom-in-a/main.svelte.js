import Root from './Root.svelte';
import renderer from './a.js';
import { set } from './state.svelte.js';
import { run } from './record.js';

const options = { renderer: renderer, anchor: false, answers: [{"node":["el","link"],"box":["el","box"],"old":[["text","first"],["el","second"]],"destroy":true},{"node":null,"box":["fragment"],"old":[["text","third"]],"destroy":true}], set };
export const test = (assert, flushSync, steps) => run(assert, flushSync, Root, options, steps);

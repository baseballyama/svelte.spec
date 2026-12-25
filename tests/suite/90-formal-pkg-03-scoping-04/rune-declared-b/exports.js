import { call, text } from './stores.js';

export default call('default');
export const named = call('named');
export const word = text('word');
export const subscribe = call('namespace').subscribe;

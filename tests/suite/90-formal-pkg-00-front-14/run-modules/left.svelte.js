import { log } from './log.js';
export { count } from './count.svelte.js';
import { label } from './right.svelte.js';
log('left');
log(label);
export default 'default ' + label;

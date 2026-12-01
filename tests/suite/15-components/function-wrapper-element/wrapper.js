import { setContext } from 'svelte';
import Greeting from './Greeting.svelte';

/** A plain function that forwards its arguments to a component is itself usable as a component. */
export default function Wrapper(...args) {
	setContext('greeting', 'hello');
	return Greeting(...args);
}

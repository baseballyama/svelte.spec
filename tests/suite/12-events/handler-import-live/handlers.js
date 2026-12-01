export let handler = () => console.log('first');

export function replace() {
	handler = () => console.log('second');
}

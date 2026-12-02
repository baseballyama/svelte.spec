let greeting = $state('Hello');

export function get_translation() {
	return greeting;
}

export function toggle_translation() {
	greeting = greeting === 'Hello' ? 'Hola' : 'Hello';
}

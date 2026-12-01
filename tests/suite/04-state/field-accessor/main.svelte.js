class Todo {
	done = $state(false);
	text = $state.raw('');

	constructor(text) {
		this.text = text;
		this.id = 1;
	}
}

export function run() {
	const todo = new Todo('write');
	const descriptor = Object.getOwnPropertyDescriptor(Todo.prototype, 'done');
	return [
		Object.keys(todo),
		JSON.stringify(todo),
		Object.hasOwn(todo, 'done'),
		'done' in todo,
		typeof descriptor.get,
		typeof descriptor.set,
		descriptor.enumerable,
		todo.text
	];
}

export interface Todo {
	text: string;
	done: boolean;
}

export function createTodos(initial: string[]) {
	const items: Todo[] = $state(initial.map((text) => ({ text, done: false })));
	const remaining: number = $derived(items.filter((t) => !t.done).length);

	return {
		get items(): Todo[] {
			return items;
		},
		get remaining(): number {
			return remaining;
		},
		toggle(text: string): void {
			const todo = items.find((t) => t.text === text);
			if (todo) todo.done = !todo.done;
		}
	};
}

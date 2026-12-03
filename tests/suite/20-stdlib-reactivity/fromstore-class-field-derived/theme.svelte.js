import { fromStore, writable } from 'svelte/store';

export function create() {
	const store = writable({ theme: 'dark' });

	class ThemeState {
		#storeState = fromStore(store);
		value = $derived(this.#storeState.current);

		constructor() {
			this.stop = $effect.root(() => {
				$effect(() => {
					console.log(this.value.theme);
				});
			});
		}
	}

	return { store, themeState: new ThemeState() };
}

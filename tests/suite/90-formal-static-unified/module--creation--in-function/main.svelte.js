import App from './App.svelte';
export function mount() {
	new App({ target: document.body });
}

<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5 } = $props();
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{v0}éxx&#125;&amp;a{v1}<em data-c="&#123;&#123;{v2}1&#125;&#125;Z'a">xZ1Zéaxx&#123;{#key "1>{"}{#if "b"}{v3}x&#125;Z{"xx>\né\""}<pre>y z{true}{v4}</pre>{:else}—&lt;><small id={true} data-s="—>>">&#123;'{v5}<pre>p
 q—bé></pre></small>{/if}{/key}</em>

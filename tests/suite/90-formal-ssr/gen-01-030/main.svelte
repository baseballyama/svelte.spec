<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7 } = $props();
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#if v0}<i>{#if v1}a&#125;'x&#125;{:else}{""}{/if}{#key v2}Z&lt;1Za"{/key}{#if v3}{true}{v4}{/if}</i>{#each v5 as it0}{"{Zé"}{false}<div>{it0}&amp;&amp;</div>{it0}{true}{it0}{:else}<em title={true}>>&#123;&lt;'{""}{43}</em>{/each}&lt;Z'—1{/if}{v6}{v7}<div><style>.a{color:red}</style></div>

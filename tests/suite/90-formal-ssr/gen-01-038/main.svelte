<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

&lt; "&#125;&amp;&lt;{v0}{#if v1}<pre>p
 q"1<section>{v2}&#125;>"<code data-c="——{"'}\""}1éx&quot;&lt;&lt;">{v3}{" ba'"}&lt;1Zaéx</code></section></pre>{#key v4}{40}{#if v5}{v6}11&#123;<img alt={v7} />{/if}{/key}{#key v8}{#if v9}{v10}{"a&—>\n"}éZ{:else}{"&a"}{v11}"1{/if}<br />b"&#123;'{true}{v12}{/key}{:else}{v13}aZba<div><style>b{margin:0}</style></div>{/if}<mark>{v14}{"1{ba"}<br />{#if v15}{#key v16}b1<span data-l="h" onclick={h0}>&#123;1"x&amp;{v17}a"1—</span>{/key}{#if v18}&lt;&#125;b&#123;>>{v19}{/if}{/if}</mark>

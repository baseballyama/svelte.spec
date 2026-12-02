<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25 } = $props();
	const h0 = () => console.log('h0');
	const h1 = () => console.log('h1');
	const h2 = () => console.log('h2');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#if "'>x1"}<span data-l="h" onclick={h0}>1—x{v0}</span>{null}{v1}{v2}{#key v3}{#if v4}{v5}{v6}{v7}{:else}Z'b>{v8}<div title={" "} aria-label={88}>{""}{v9}''a</div>{/if}{#if v10}{v11}{v12}&#123; "—&lt;<em>{"<Zx"}<small data-s="&lt;&#125;">{v13}<img alt={v14} /></small></em>{/if}{/key}{/if}<label>{#key v15}{#each v16 as it0, i0}{" a&é}"}<div><style>b{margin:0}</style></div>{/each}{#key v17}abZ—Za<pre>p
 q—>>&#123;é'&amp;&amp;<span data-l="h" onclick={h1}>{"\"—\""}{v18}</span></pre>{/key}é&#125;{v19}{"Z<&—'"}{/key}{#key v20}{v21}bZ{v22}{#key v23}&lt;'>''"b&#123;<span data-l="h" onclick={h2}>{v24}</span>{/key}{v25}{/key}</label>

<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15 } = $props();
	const h0 = () => console.log('h0');
	const h1 = () => console.log('h1');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

<b lang="en">{#key v0}<span data-l="h" onclick={h0}>{""}{v1}</span>{v2}{/key}<span>{#if ""}{v3}{v4}{v5}<label>{v6}{v7}>Z&lt;&lt;<em id={v8}>{v9}Z—éx1a</em></label>{/if}<em data-c="1'&quot;x{v10}'&#123;">é —1</em></span></b>—  
&#123;a{"a}"}<label id={v11} title={"Z&"}>{#each v12 as it0, i0}{#key v13}{v14}b&#125;{false}<b data-c="'&amp;é&quot;{113}éx	&lt;é" title={"'"}>{"\""}<em title={it0}>b >Z&#123;<span data-l="h" onclick={h1}>{i0}1x"&amp;</span></em></b>{/key}{:else}{#key "\"\"\t\"\né"}{"1x{\""}<input type="text" required={v15} />{/key}{/each}</label>

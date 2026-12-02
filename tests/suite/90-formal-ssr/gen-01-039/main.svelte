<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9 } = $props();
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

&amp; '&#125;b<strong>{#if v0}<i>{v1}<strong title={v2} id={v3}>1Z—<pre>p
 qab{103}</pre></strong></i>{"}—>"}<article>éZ'{"x\"ZbZ"}</article>{/if}<i lang="en">{#if v4}&#125;>&#125;b1<span data-l="h" onclick={h0}>&amp;"Z'ba—'</span>{:else}b'b1{v5}<i data-s=">>Z">{v6}x'"><small data-s="bZ'Z">&lt;xéé{"\né"}</small></i>{/if}</i>{#if v7}<span data-l="h" onclick={h1}>{92}"'&#125;</span><span data-l="h" onclick={h2}>{v8}</span>{:else}{#each v9 as it0, i0}{it0}&lt;"	a&lt;{it0}{/each}{/if}</strong>

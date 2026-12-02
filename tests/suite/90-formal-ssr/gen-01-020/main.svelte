<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11 } = $props();
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

&amp;"{v0}{v1}{#each v2 as it0}<b id={v3}><br /><label>{it0}&#123;—Z&amp;{it0}<mark title={it0} data-c="Z1&#125;'1a{it0}&lt;x&amp;&quot;b&amp;">xé&amp;x'<pre>xZ "&#125;</pre></mark></label>{#each v4 as it1}b1{:else}{"'<>b"}"1<pre>x&amp;&lt;"'<section title={"'}\t&x{"}>{v5}{v6}—Z<input type="text" disabled={v7} /></section></pre>{/each}</b>{#key null}>aZ'1a&amp;<strong aria-label={">"}>—"&#125;bZb"Z1<input type="text" disabled={v8} readonly={v9} /></strong><i title={">—\"1\t"}>{it0}{true}<input type="text" name={it0} /></i>{/key}{:else}<br /><span><input type="text" required={v10} /></span>{/each}{"'x}>a"}é'&amp;a{v11}

<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21 } = $props();
	const h0 = () => console.log('h0');
	const h1 = () => console.log('h1');
	const h2 = () => console.log('h2');
	const h3 = () => console.log('h3');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#if v0}<span data-l="h" onclick={h0}>&lt;é&#123;é1&#123;é &#123;1Z'b
&amp;—</span>{:else}{#if v1}{#if 52}{null}{:else}>
'é&#123;a1 'x" 	&amp;—><span data-l="h" onclick={h1}>{"}>\t'"}{113}{true}</span>{/if}{:else}{#if v2}— Z&amp;<img alt={v3} />{:else}{null}<strong>&#123;&#125;	
b—{v4}{" >\n"}</strong>{/if}&amp;b<img alt={"\té"} />{/if}<mark data-c="b—{""}'éx&#125;é" data-s="&#125;&#125;a&#123;é">{#key "'"}&amp;a{v5}1>—<mark lang="en" aria-label={"Z {a\t"}>{v6}{v7}>—<span data-c="1&#123;&#123;x&amp;{v8}>Z'&#125;aa" aria-label={v9}>{v10}</span></mark>{/key}<strong data-c="'x&lt;>&quot;{v11}&amp;
x'&#123;&lt;">&lt;'bx—&amp;
&#125;><em title={118} aria-label={62}>{v12}{false}{65}<small title={v13} id={v14}>{"é>{\n\t"}</small></em></strong><div><style>.a{color:red}</style></div></mark><code>{#if v15}&#125;&amp;<span data-l="h" onclick={h2}>&#125;1'a&amp; ''&amp;Z>—"</span>{/if}<i data-c="é&#123;&quot;'1{"x"}&quot;a—">{v16}Za &lt;1b &#125;&#123;</i>{#if v17}>&#123;&#123;&amp;'{/if}</code>{/if}{#key v18}<mark title={v19}>{#if v20}&#123;a b—<span data-l="h" onclick={h3}>&#125;
 Z&amp;—</span>{:else}"a{"''—<><"}{27}<img alt={"\">é\"—x"} />{/if}{v21}</mark><div><style>b{margin:0}</style></div>{/key}

<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

<div data-k="1" {...{ onclickcapture: h(11), onmyevent: h(12) }} use:run={fires('click', true)} {@attach fires('myevent', false)}>
	<div data-k="2" {...{ onclick: h(1), onclickcapture: h(2), onmyevent: h(3), onscroll: h(4) }} use:run={fires('click', true)} {@attach fires('myevent', true)} use:run={fires('scroll', false)} {@attach fires('other', true)}></div>
	<C2 />
	{#if s.v[0]}
		<div data-k="4" {...{ onkeydown: h(8), onfoo: h(9), onfoocapture: h(10) }} use:run={fires('keydown', true)} {@attach fires('foo', false)}>
			<div data-k="5" {...{ onfoo: h(7) }} use:run={fires('foo', true)}></div>
		</div>
	{/if}
</div>

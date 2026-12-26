<script>
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D5 = $derived([null, C3, C4][g.v4[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e8{path}]<div data-l="e8{path}">
		[e7{path}]<div data-l="e7{path}"></div>
	</div>
	[e9{path}]<div data-l="e9{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e11{path}]<div data-l="e11{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e10{path}]<div data-l="e10{path}"></div>
	</div>
	[e12{path}]<div data-l="e12{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
{:else if g.v0[0] === 2}
	[e14{path}]<div data-l="e14{path}">
		[e13{path}]<div data-l="e13{path}"></div>
	</div>
	[e15{path}]<div data-l="e15{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e17{path}]<div data-l="e17{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e16{path}]<div data-l="e16{path}"></div>
	</div>
	[e18{path}]<div data-l="e18{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
{:else}
	[e2{path}]<div data-l="e2{path}">
		[e1{path}]<div data-l="e1{path}"></div>
	</div>
	[e3{path}]<div data-l="e3{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e5{path}]<div data-l="e5{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e4{path}]<div data-l="e4{path}"></div>
	</div>
	[e6{path}]<div data-l="e6{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
{/if}
{#key g.v1[0]}
	[e20{path}]<div data-l="e20{path}">
		[e19{path}]<div data-l="e19{path}"></div>
	</div>
	[e21{path}]<div data-l="e21{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e23{path}]<div data-l="e23{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e22{path}]<div data-l="e22{path}"></div>
	</div>
	[e24{path}]<div data-l="e24{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
{/key}
{#each g.v2 as k1 (k1)}
	[e26{path}.{k1}]<div data-l="e26{path}.{k1}">
		[e25{path}.{k1}]<div data-l="e25{path}.{k1}"></div>
	</div>
	[e27{path}.{k1}]<div data-l="e27{path}.{k1}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e29{path}.{k1}]<div data-l="e29{path}.{k1}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e28{path}.{k1}]<div data-l="e28{path}.{k1}"></div>
	</div>
	[e30{path}.{k1}]<div data-l="e30{path}.{k1}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
{/each}
<hr />
{#snippet s1()}
	[e32{path}]<div data-l="e32{path}">
		[e31{path}]<div data-l="e31{path}"></div>
	</div>
	[e33{path}]<div data-l="e33{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e35{path}]<div data-l="e35{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e34{path}]<div data-l="e34{path}"></div>
	</div>
	[e36{path}]<div data-l="e36{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
{/snippet}
{#snippet s2()}
	[e38{path}]<div data-l="e38{path}">
		[e37{path}]<div data-l="e37{path}"></div>
	</div>
	[e39{path}]<div data-l="e39{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e41{path}]<div data-l="e41{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e40{path}]<div data-l="e40{path}"></div>
	</div>
	[e42{path}]<div data-l="e42{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
{/snippet}
{@render [null, s1, s2][g.v3[0] ?? 0]?.()}
<D5 {g} path="{path}" />
<svelte:element this={[null, 'section', 'article', 'main'][g.v5[0] ?? 0]} data-l="e61{path}" out:t={{ i: 0, dur: 96 }} data-d="96" onintrostart={g.start} onoutrostart={g.start}>[e61{path}]
	[e56{path}]<div data-l="e56{path}">
		[e55{path}]<div data-l="e55{path}"></div>
	</div>
	[e57{path}]<div data-l="e57{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e59{path}]<div data-l="e59{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e58{path}]<div data-l="e58{path}"></div>
	</div>
	[e60{path}]<div data-l="e60{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
</svelte:element>

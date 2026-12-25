<div class="x"><p class="a k" id="i"><span class="c">t</span></p><p class="b"><span class="a">t</span></p>{@html '<p>h</p><span>h</span><em>h</em><i>h</i>'}</div><section class="y"><p class="a"><em class="c">t</em></p></section>

<style>
	:global(section), :global(.x) {
		.c:not(#i.b:has(.a #i.c), .x:has(#i ~ p, .c.x) ~ section.b) { z-index: 1; order: 1; }
	}
	:global(:not(#q):not(#q):not(.q):not(.q):not(.q):not(.q):not(.q):not(.q)) { z-index: 2; }
	:global(:not(#q):not(#q):not(.q):not(.q):not(.q):not(.q):not(.q):not(q):not(q):not(q):not(q):not(q):not(q):not(q):not(q):not(q):not(q):not(q):not(q)) { order: 2; }
</style>

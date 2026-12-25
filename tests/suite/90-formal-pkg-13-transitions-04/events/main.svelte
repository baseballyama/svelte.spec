<script>
	import { h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h52, h53, h60, h61, h62, h63, h70, h71, h72, h73, h80, h81, h82, h83, listen, listeners, look, t2_0, t3_0, write } from './trace.svelte.js';

	export { write, listen };
</script>

<div id="e1" onintrostart={h10} onintrostartcapture={h20} onintroend={h11} onintroendcapture={h21} onoutrostart={h12} onoutrostartcapture={h22} onoutroend={h13} onoutroendcapture={h23} {@attach listeners([["introstart", true, h30], ["introend", true, h31], ["outrostart", true, h32], ["outroend", true, h33]])}>
	{#if look(0).length}
		<div id="e2" transition:t2_0.fn onintrostart={h40} onintrostartcapture={h50} onintroend={h41} onintroendcapture={h51} onoutrostart={h42} onoutrostartcapture={h52} onoutroend={h43} onoutroendcapture={h53} {@attach listeners([["introstart", false, h60], ["introstart", true, h70], ["introend", false, h61], ["introend", true, h71], ["outrostart", false, h62], ["outrostart", true, h72], ["outroend", false, h63], ["outroend", true, h73]])}>
			<div id="e3" transition:t3_0.fn {@attach listeners([["introstart", false, h80], ["introend", false, h81], ["outrostart", false, h82], ["outroend", false, h83]])}></div>
		</div>
	{/if}
</div>

<script>
	import { log, fire, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = function () { return (log('v14', undefined), s3++); };
	s1 = null;
	setC0(undefined);

	export const steps = {
		"(s0 = () => log('v3', $effect.tracking()))": () => (s0 = () => log('v3', $effect.tracking())),
		"(s1 = function () { return log('v4', $effect.tracking()); })": () => (s1 = function () { return log('v4', $effect.tracking()); }),
		"(s2 = 10)": () => (s2 = 10),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = 'text')": () => (s0 = 'text'),
		"(s1 = 7)": () => (s1 = 7),
		"(s2 = 11)": () => (s2 = 11),
		"setC0(7)": () => setC0(7),
		"fire(1, 'click')": () => fire(1, 'click'),
		"(s0 = () => ((log('v5', undefined), s3++)))": () => (s0 = () => ((log('v5', undefined), s3++))),
		"(s1 = () => log('v6', s2))": () => (s1 = () => log('v6', s2)),
		"(s2 = 12)": () => (s2 = 12),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s0 = () => ((log('v7', undefined), (s2 = 2))))": () => (s0 = () => ((log('v7', undefined), (s2 = 2)))),
		"(s1 = function () { return log('v8', $effect.tracking()); })": () => (s1 = function () { return log('v8', $effect.tracking()); }),
		"(s2 = 13)": () => (s2 = 13),
		"(s0 = () => ((log('v9', undefined), (s2 = 0))))": () => (s0 = () => ((log('v9', undefined), (s2 = 0)))),
		"(s2 = 14)": () => (s2 = 14),
		"setC0(() => log('v10', $effect.tracking()))": () => setC0(() => log('v10', $effect.tracking())),
		"(s0 = 7)": () => (s0 = 7),
		"(s1 = () => log('v11', undefined))": () => (s1 = () => log('v11', undefined)),
		"(s2 = 15)": () => (s2 = 15),
		"(s0 = () => ((log('v12', undefined), (s2 = 1))))": () => (s0 = () => ((log('v12', undefined), (s2 = 1)))),
		"(s2 = 16)": () => (s2 = 16),
		"fire(0, 'click')": () => fire(0, 'click'),
		"(s1 = () => log('v13', $effect.tracking()))": () => (s1 = () => log('v13', $effect.tracking())),
		"(s2 = 17)": () => (s2 = 17),
		"setC0(undefined)": () => setC0(undefined)
	};
</script>

<div data-n="0" onclick={null} onping={() => log('v1', undefined)}>
	<div data-n="1" {...{}} onclick={[...[s0]][0]} onpingcapture={log('v2', d0)}></div>
</div>
<svelte:element this="div" data-n="2" onclick={[...[d0]][0]} onpingcapture={s0}></svelte:element>

<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = 7;
	s1 = () => log('v13', d1);
	setC0(null);

	export const steps = {
		"(s0 = () => log('v5', $effect.tracking()))": () => (s0 = () => log('v5', $effect.tracking())),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 10)": () => (s2 = 10),
		"fire(4, 'click')": () => fire(4, 'click'),
		"(s0 = 7)": () => (s0 = 7),
		"(s2 = 11)": () => (s2 = 11),
		"setC0(function () { return (log('v6', undefined), (s2 = 0)); })": () => setC0(function () { return (log('v6', undefined), (s2 = 0)); }),
		"fire(3, 'click')": () => fire(3, 'click'),
		"(s0 = function () { return (log('v7', undefined), (s2 = 0)); })": () => (s0 = function () { return (log('v7', undefined), (s2 = 0)); }),
		"(s1 = () => ((log('v8', undefined), (s2 = 1))))": () => (s1 = () => ((log('v8', undefined), (s2 = 1)))),
		"(s2 = 12)": () => (s2 = 12),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s0 = () => ((log('v9', undefined), s3++)))": () => (s0 = () => ((log('v9', undefined), s3++))),
		"(s1 = 'text')": () => (s1 = 'text'),
		"(s2 = 13)": () => (s2 = 13),
		"setC0(() => ((log('v10', undefined), s3++)))": () => setC0(() => ((log('v10', undefined), s3++))),
		"(s2 = 14)": () => (s2 = 14),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"(s0 = function () { return log('v11', d1); })": () => (s0 = function () { return log('v11', d1); }),
		"(s2 = 15)": () => (s2 = 15),
		"fire(0, 'click')": () => fire(0, 'click'),
		"(s0 = null)": () => (s0 = null),
		"(s2 = 16)": () => (s2 = 16),
		"fire(4, 'ping')": () => fire(4, 'ping'),
		"(s0 = 'text')": () => (s0 = 'text'),
		"(s1 = () => log('v12', undefined))": () => (s1 = () => log('v12', undefined)),
		"(s2 = 17)": () => (s2 = 17),
		"fire(1, 'click')": () => fire(1, 'click')
	};
</script>

<svelte:element this="div" data-n="0" onclick={c0}>
	<div data-n="1" onclick={s3 ? d0 : null} onping={log('v1', s2) ? s0 : s1} onpingcapture={[...[s0]][0]}>
		<div data-n="2" onclick={s1} onping={log('v2', s2) ? (s2 ? s0 : s1) : d0} onpingcapture={s3 ? d0 : null}></div>
	</div>
</svelte:element>
<svelte:element this="div" data-n="3" onclick={s3 ? d0 : null} onping={log('v3', s2) ? c0 : (s2 ? s0 : s1)} onpingcapture={[...[s0]][0]}>
	<div data-n="4" onping={() => log('v4', d1)} onpingcapture={s1}></div>
</svelte:element>

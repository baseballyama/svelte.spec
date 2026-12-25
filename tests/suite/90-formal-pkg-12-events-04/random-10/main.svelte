<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = function () { return log('v18', undefined); };
	s1 = 'text';
	setC0(null);

	export const steps = {
		"(s0 = () => ((log('v5', undefined), s3++)))": () => (s0 = () => ((log('v5', undefined), s3++))),
		"(s1 = () => ((log('v6', undefined), (s2 = 2))))": () => (s1 = () => ((log('v6', undefined), (s2 = 2)))),
		"(s2 = 10)": () => (s2 = 10),
		"fire(4, 'ping')": () => fire(4, 'ping'),
		"(s0 = 'text')": () => (s0 = 'text'),
		"(s1 = () => ((log('v7', undefined), (s2 = 1))))": () => (s1 = () => ((log('v7', undefined), (s2 = 1)))),
		"(s2 = 11)": () => (s2 = 11),
		"setC0(() => ((log('v8', undefined), s3++)))": () => setC0(() => ((log('v8', undefined), s3++))),
		"fire(2, 'click')": () => fire(2, 'click'),
		"(s0 = () => ((log('v9', undefined), (s2 = 2))))": () => (s0 = () => ((log('v9', undefined), (s2 = 2)))),
		"(s1 = () => ((log('v10', undefined), (s2 = 1))))": () => (s1 = () => ((log('v10', undefined), (s2 = 1)))),
		"(s2 = 12)": () => (s2 = 12),
		"(s0 = () => log('v11', undefined))": () => (s0 = () => log('v11', undefined)),
		"(s1 = () => log('v12', undefined))": () => (s1 = () => log('v12', undefined)),
		"(s2 = 13)": () => (s2 = 13),
		"(s0 = null)": () => (s0 = null),
		"(s1 = () => ((log('v13', undefined), (s2 = 2))))": () => (s1 = () => ((log('v13', undefined), (s2 = 2)))),
		"(s2 = 14)": () => (s2 = 14),
		"(s0 = () => log('v14', undefined))": () => (s0 = () => log('v14', undefined)),
		"(s1 = () => ((log('v15', undefined), (s2 = 1))))": () => (s1 = () => ((log('v15', undefined), (s2 = 1)))),
		"(s2 = 15)": () => (s2 = 15),
		"setC0(7)": () => setC0(7),
		"(s0 = () => log('v16', s2))": () => (s0 = () => log('v16', s2)),
		"(s1 = () => ((log('v17', undefined), s3++)))": () => (s1 = () => ((log('v17', undefined), s3++))),
		"(s2 = 16)": () => (s2 = 16),
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = undefined)": () => (s1 = undefined),
		"(s2 = 17)": () => (s2 = 17),
		"fire(1, 'click')": () => fire(1, 'click')
	};
</script>

<div data-n="0" {...{}} onping={log('v1', undefined)} onpingcapture={() => ((log('v2', undefined), s3++))}>
	<div data-n="1" {...{}} onclick={log('v3', s2) ? s1 : (s2 ? s0 : s1)} onping={[...[(s3 ? d0 : null)]][0]} onpingcapture={s3 ? d0 : null}>
		<div data-n="2" onclick={s0} onping={c0} onpingcapture={log('v4', s2) ? d0 : s1}></div>
	</div>
</div>
<div data-n="3" onclick={null} onpingcapture={[...[s1]][0]}>
	<svelte:element this="div" data-n="4" onclick={c0} onpingcapture={7}></svelte:element>
</div>

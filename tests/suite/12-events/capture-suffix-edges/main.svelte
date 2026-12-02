<div
	onclickcapturecapture={(e) => console.log('clickcapture capture', e.eventPhase)}
	oncapturex={(e) => console.log('capturex', e.eventPhase)}
	onpingcapture={(e) => console.log('ping capture', e.eventPhase)}
	onping={(e) => console.log('ping bubble', e.eventPhase)}
>
	<span></span>
</div>

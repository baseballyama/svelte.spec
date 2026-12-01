<div ongotpointercapture={(e) => console.log('got', e.eventPhase)} onlostpointercapturecapture={(e) => console.log('lost capture', e.eventPhase)}>
	<span ongotpointercapture={() => console.log('got span')}></span>
</div>
